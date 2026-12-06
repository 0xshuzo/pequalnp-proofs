#!/usr/bin/env python3
"""Tests of the batch replay:  python3 -I tools/batch-replay.test.py

tools/batch-replay.py on verdict blocks and selections written here by the team; `gh api` is never called (every
read is replaced by a fixture). No outside file is ever read. Exit 0 all hold, 1 not.
"""
import contextlib, importlib.util, io, json, os, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("batch_replay", os.path.join(HERE, "batch-replay.py"))
br = importlib.util.module_from_spec(spec); spec.loader.exec_module(br)

H = "a" * 64; BASE = "b" * 40; HEAD = "c" * 40


def offline(path, raw=False):
    raise AssertionError(f"gh api called: {path}")


br.api = offline


def accepted(rests, file_sha=H, stmt_sha=H, **man_extra):
    man = json.dumps({"rests_on": rests, **man_extra}); out = json.dumps({"file_sha256": file_sha, "statement_sha256": stmt_sha})
    return ["----- last line -----", "  | ACCEPTED L_x_1", "----- MANIFEST -----", "  | MANIFEST " + man,
            f"base commit: {BASE}", "OUTSIDE " + out, "VERDICT: ACCEPTED L_x_1"]


class Evidence(unittest.TestCase):
    def test_whole_record_holds(self):
        rec, why = br.evidence(accepted([{"sha256": H}]))
        self.assertIsNone(why); self.assertEqual(rec["file_sha256"], H)

    def test_null_rests_on_entry_is_refused_not_a_crash(self):
        for bad in (None, "x", 7, [H]):
            rec, why = br.evidence(accepted([{"sha256": H}, bad]))
            self.assertIsNone(rec); self.assertIn("rests-on entry is not an object", why)

    def test_a_number_is_never_a_hash(self):
        n = int("1" * 64)
        for args in (([{"sha256": n}],), ([{"sha256": H}], n), ([{"sha256": H}], H, n)):
            rec, why = br.evidence(accepted(*args))
            self.assertIsNone(rec, args); self.assertIn("missing evidence", why)

    def test_the_checker_record_statement_hash_is_the_runner_one(self):
        # tools/check-lean.mjs's MANIFEST carries statement_sha256 (the runner's hash of the same file): read and compared.
        rec, why = br.evidence(accepted([{"sha256": H}], statement_sha256=H))
        self.assertIsNone(why); self.assertEqual(rec["manifest"]["statement_sha256"], rec["statement_sha256"])
        for bad in ("d" * 64, int("1" * 64), None):
            rec, why = br.evidence(accepted([{"sha256": H}], statement_sha256=bad))
            self.assertIsNone(rec, bad); self.assertIn("statement hash", why)


SINGLE = [f"pull request: 5   gap: G1", f"head commit: {HEAD}", f"base commit: {BASE}",
          "----- last line -----", "  | REJECTED L_x_1", "VERDICT: REJECTED L_x_1"]
ENV = ["env:", "  PR: 5", "  GAP: G1", "  KIND: check", "  CORES: 4", "##[endgroup]"]


@contextlib.contextmanager
def patched(**kw):
    old = {k: getattr(br, k) for k in kw}
    for k, v in kw.items(): setattr(br, k, v)
    try:
        yield
    finally:
        for k, v in old.items(): setattr(br, k, v)


class Selection(unittest.TestCase):
    def test_prepare_refuses_a_duplicated_pull_request(self):
        def api(path, raw=False):
            return {"head_sha": BASE, "created_at": "2026-12-01T00:00:00Z"} if "/runs/" in path else \
                   {"state": "open", "head": {"sha": HEAD}, "updated_at": "2026-11-30T00:00:00Z"}
        single = lambda run: ({"id": 9, "name": "check"}, [], ENV, br.env_of(ENV), SINGLE)
        with tempfile.TemporaryDirectory() as d, patched(api=api, single_of=single), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit) as e:
                br.prepare(os.path.join(d, "sel.json"), ["5:1", "5:1"])
            self.assertIn("pr 5", str(e.exception.code)); self.assertIn("more than once", str(e.exception.code))

    def compare(self, picked):
        p = {"entry": {"pr": "5", "gap": "G1", "kind": "check", "cores": "4", "read": ""}, "run": 1, "job": 9,
             "base": BASE, "verdict": "VERDICT: REJECTED L_x_1", "head": HEAD, "single_seconds": {}}
        def api(path, raw=False):
            if path.endswith("/jobs"):
                return {"jobs": [{"id": 8, "name": "batch", "conclusion": "success"}]}
            if "/logs" in path:
                return ""
            if path.endswith("/runs/100"):
                return {"head_sha": BASE, "path": ".github/workflows/batch-judge.yml", "status": "completed", "conclusion": "success"}
            return {"head_sha": BASE, "path": ".github/workflows/authoritative.yml", "status": "completed"}
        blocks = lambda ls: ({"0": SINGLE}, {"5": {"pr": "5", "i": 0, "verdict": "VERDICT: REJECTED L_x_1", "seconds": 1}}, None, set(), True)
        with tempfile.TemporaryDirectory() as d, patched(api=api, batch_blocks=blocks, check_job=lambda r: ({"id": 7}, []),
                                                         block_of=lambda j: (ENV, SINGLE, br.mask(SINGLE))):
            out = os.path.join(d, "sel.json")
            json.dump({"picked": [p] * picked, "list": [p["entry"]] * picked}, open(out, "w"))
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                br.compare(out, "100", ["5:200"])
            return buf.getvalue()

    def test_compare_counts_one_pull_request_once(self):
        self.assertIn("COUNTED 1/1", self.compare(1))

    def test_compare_refuses_a_duplicated_pull_request(self):
        with self.assertRaises(SystemExit) as e:
            self.compare(2)
        self.assertIn("more than once", str(e.exception.code))


if __name__ == "__main__":
    sys.exit(0 if unittest.main(exit=False).result.wasSuccessful() else 1)
