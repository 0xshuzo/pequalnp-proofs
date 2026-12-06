// node --test tools/check-lean-record.test.mjs
// The record tools/check-lean.mjs prints on acceptance (MANIFEST) carries the statement hash the runner records.
//
// check-lean.mjs runs as a script from its first line, so it cannot be imported; as check-lean-config.test.mjs does,
// this reads the block between "---- record: BEGIN" and "---- record: END" as text and runs it with sha256. The
// runner's hash is computed here the runner's own way (authoritative.yml: `sha256sum ... in/statement.txt` from $W,
// then awk '$2 == "in/statement.txt" { print $1 }'), on a fixture statement written the guard's way (writeFileSync of
// the desk's text, byte for byte). No Lean is run.
import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const HERE = dirname(fileURLToPath(import.meta.url));
const SOURCE = readFileSync(join(HERE, 'check-lean.mjs'), 'utf8');
const sha256 = (bytes) => createHash('sha256').update(bytes).digest('hex');

const record = () => {
  const a = SOURCE.indexOf('// ---- record: BEGIN'); const b = SOURCE.indexOf('// ---- record: END');
  assert.ok(a > 0 && b > a, 'the record block markers are in check-lean.mjs');
  return new Function('sha256', `${SOURCE.slice(a, b)}\nreturn record;`)(sha256);
};

const runnerHash = (W) => {
  const sum = spawnSync('/bin/sh', ['-c', 'cd "$1" && sha256sum in/statement.txt | awk \'$2 == "in/statement.txt" { print $1 }\'', 'sh', W], { encoding: 'utf8' });
  assert.equal(sum.status, 0, sum.stderr);
  return sum.stdout.trim();
};

test('the record carries the statement hash the runner records for the same file', () => {
  const W = mkdtempSync(join(tmpdir(), 'check-lean-record-'));
  try {
    mkdirSync(join(W, 'in'));
    for (const text of ['∀ n : ℕ, n + 0 = n', '1 = 1\n', '(fun x : ℕ => x) 3 = 3  -- ünïcode, no newline']) {
      writeFileSync(join(W, 'in', 'statement.txt'), text);   // the guard's put(): the posted text, byte for byte
      const rests = [{ module: 'PEqualNP.Outside.L_x_1', sha256: 'a'.repeat(64) }];
      const r = record()(rests, [], readFileSync(join(W, 'in', 'statement.txt')));
      const want = runnerHash(W);
      assert.match(want, /^[0-9a-f]{64}$/);
      assert.equal(r.statement_sha256, want, text);
      assert.deepEqual(Object.keys(r), ['rests_on', 'defs', 'statement_sha256']);
      assert.deepEqual(r.rests_on, rests);
    }
  } finally {
    rmSync(W, { recursive: true, force: true });
  }
});
