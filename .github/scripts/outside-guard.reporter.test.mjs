// node --test .github/scripts/outside-guard.reporter.test.mjs
// THE REPORTER FILE (drain owner ruling 6b15b09c9a83): a contributor who reported a finished proof first may have their
// own file judged on a unit another proof already settled, as lean/PEqualNP/Outside/reporter/<stem>__<hash8>.lean,
// <hash8> the first 8 hex of sha256 of the lowercased login, by a run of kind surplus only, and never landed.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { checkPr, checkGap, checkFileKind, checkProofFile, checkOwnNamespace } from './outside-guard.mjs';
import { pathAllowed } from './land-by-push.mjs';

const HERE = dirname(fileURLToPath(import.meta.url));
const h8 = (login) => createHash('sha256').update(login.toLowerCase()).digest('hex').slice(0, 8);
const ME = h8('SomeOne');   // the login's case does not matter
const FULL = createHash('sha256').update('someone').digest('hex');   // the author's full hash, what the desk lists
const TWIN = ME + 'f'.repeat(56);   // another account's full hash with the same first 8 hex (a fixture; nothing is ground)
const RP = (stem = 'L_meta_801', h = ME) => `lean/PEqualNP/Outside/reporter/${stem}__${h}.lean`;
const MOD = `PEqualNP.Outside.reporter.L_meta_801__${ME}`;
const blob = 'b'.repeat(40);
const pr = (more = {}) => ({ state: 'open', base: { repo: { full_name: 'o/r' }, ref: 'main' }, head: { sha: 'a'.repeat(40) }, user: { login: 'SomeOne' }, changed_files: 1, ...more });
const prOf = (file, more) => checkPr(pr(more), [{ filename: file, status: 'added', sha: blob }], { tree: [{ path: file, type: 'blob', mode: '100644', sha: blob, size: 60 }] }, 'o/r', 'main');
const pick801 = (x) => x.id === 'L-meta-801';
const done = (more = {}) => ({ gaps: [], checked: [{ id: 'L-meta-801', file: 'lean/PEqualNP/Outside/L_meta_801.lean', module: 'PEqualNP.Outside.L_meta_801', statement: 'True', imports: ['PEqualNP.Defs'], reporters: [FULL], ...more }], withdrawn: {} });
const open = { gaps: [{ id: 'L-meta-801', file: 'lean/PEqualNP/Outside/L_meta_801.lean', module: 'PEqualNP.Outside.L_meta_801', statement: 'True', imports: [] }], checked: [], withdrawn: {} };

test('reporter: an added reporter file of the author passes the pull-request check', () => {
  const r = prOf(RP());
  assert.equal(r.file, RP()); assert.equal(r.module, MOD); assert.equal(r.author_sha256, FULL);
});
test('reporter: a hash8 that is not the author\'s refuses, naming the right path', () => {
  assert.throws(() => prOf(RP('L_meta_801', '0123abcd')), (e) => e.message === `the reporter file must be named with the first 8 hex of sha256 of your lowercased login; for this account it is ${RP()}`);
});
test('reporter: a reporter file that is not added refuses', () => {
  assert.throws(() => checkPr(pr(), [{ filename: RP(), status: 'modified', sha: blob }], { tree: [] }, 'o/r', 'main'), /must be added, not modified/);
});
test('reporter: a second file in the pull request refuses', () => {
  assert.throws(() => prOf(RP(), { changed_files: 2 }), /changes 2 files; one file per pull request/);
  assert.throws(() => checkPr(pr(), [{ filename: RP(), status: 'added', sha: blob }, { filename: 'lean/PEqualNP/Outside/L_meta_802.lean', status: 'added', sha: blob }], { tree: [] }, 'o/r', 'main'), /one file per pull request/);
});
test('reporter: malformed reporter paths refuse as not an outside file', () => {
  for (const f of [RP('L_meta_801', 'ABCDEF12'), RP('L_meta_801', '0123abc'), RP('R_meta_801_1'), 'lean/PEqualNP/Outside/reporter/L_meta_801.lean', 'lean/PEqualNP/Outside/reporter/x/L_meta_801__0123abcd.lean'])
    assert.throws(() => prOf(f), /the one file must be/, f);
});
test('reporter: only a run of kind surplus judges a reporter file', () => {
  assert.equal(checkFileKind(RP(), 'surplus'), RP());
  for (const k of ['check', 'refute', 'reduce', undefined]) assert.throws(() => checkFileKind(RP(), k), /is a reporter file \(reporter\/<stem>__<hash8>\); it is judged only by a run of kind surplus/, String(k));
  for (const k of ['check', 'reduce']) assert.throws(() => checkGap(done(), pick801, RP(), k), /reporter file/, k);
});
test('reporter: a CHECKED unit whose reporters list names the account is judged against the checked statement', () => {
  assert.deepEqual(checkGap(done(), pick801, RP(), 'surplus', FULL), { id: 'L-meta-801', statement: 'True', imports: ['PEqualNP.Defs'], kind: 'surplus' });
});
test('reporter: no reporters field, or one without this account, refuses (fail closed)', () => {
  const say = `no first report is on record for this account on the step L-meta-801, so its reporter file is not judged`;
  assert.throws(() => checkGap(done({ reporters: undefined }), pick801, RP(), 'surplus', FULL), (e) => e.message === say);
  assert.throws(() => checkGap(done({ reporters: ['0'.repeat(64)] }), pick801, RP(), 'surplus', FULL), (e) => e.message === say);
  assert.throws(() => checkGap(done({ reporters: 'x' }), pick801, RP(), 'surplus', FULL), (e) => e.message === say);
});
test('reporter: the binding is the FULL hash: an 8-hex entry, a same-prefix twin and an entry not 64 lowercase hex never admit', () => {
  const say = `no first report is on record for this account on the step L-meta-801, so its reporter file is not judged`;
  assert.throws(() => checkGap(done({ reporters: [ME] }), pick801, RP(), 'surplus', FULL), (e) => e.message === say);
  // the twin is listed; the author is this account: same first 8 hex, another full hash, not admitted
  assert.throws(() => checkGap(done({ reporters: [TWIN] }), pick801, RP(), 'surplus', FULL), (e) => e.message === say);
  // the author IS the twin (an account ground to the listed prefix): its full hash is not listed, not admitted
  assert.throws(() => checkGap(done(), pick801, RP(), 'surplus', TWIN), (e) => e.message === say);
  assert.throws(() => checkGap(done({ reporters: [FULL.toUpperCase()] }), pick801, RP(), 'surplus', FULL.toUpperCase()), /author's full hash/);
  assert.throws(() => checkGap(done({ reporters: [FULL.toUpperCase()] }), pick801, RP(), 'surplus', FULL), (e) => e.message === say);
  // no author hash handed to the gap step, or one whose first 8 hex are not the file name's: refused
  assert.throws(() => checkGap(done(), pick801, RP(), 'surplus'), /author's full hash/);
  assert.throws(() => checkGap(done({ reporters: ['1'.repeat(64)] }), pick801, RP(), 'surplus', '1'.repeat(64)), /author's full hash/);
  // the right full hash admits, beside other entries and junk
  assert.equal(checkGap(done({ reporters: ['x', ME, TWIN, FULL] }), pick801, RP(), 'surplus', FULL).kind, 'surplus');
});
test('reporter: the stem must be the checked entry\'s file', () => {
  assert.throws(() => checkGap(done(), pick801, RP('L_meta_802'), 'surplus', FULL), /L_meta_802 is not the file stem of the checked step L-meta-801/);
});
test('reporter: an OPEN unit refuses, naming the ordinary file', () => {
  assert.throws(() => checkGap(open, pick801, RP(), 'surplus'), (e) => e.message === 'the step L-meta-801 is still open, so a reporter file is not judged; send lean/PEqualNP/Outside/L_meta_801.lean');
});
test('reporter: the own-namespace rule holds the reporter module', () => {
  const head = 'import Mathlib\n\n';
  const good = `${head}namespace ${MOD}\ntheorem helper : True := trivial\nend ${MOD}\n\ntheorem ${MOD} : True := ${MOD}.helper\n`;
  assert.deepEqual(checkProofFile(new TextEncoder().encode(good), [], MOD), ['Mathlib']);
  assert.throws(() => checkOwnNamespace(`${head}theorem helper : True := trivial\ntheorem ${MOD} : True := trivial\n`, MOD), /outside the file's own namespace/);
  assert.throws(() => checkOwnNamespace(`${head}theorem PEqualNP.Outside.L_meta_801 : True := trivial\n`, MOD), /the theorem must stand at the top level/);
});
test('reporter: the lander refuses the path', () => {
  assert.equal(pathAllowed(RP()), false);
  assert.equal(pathAllowed('lean/PEqualNP/Outside/L_meta_801.lean'), true);
});
test('reporter: the gap mode writes kind surplus and checker kind check', () => {
  const d = mkdtempSync(join(tmpdir(), 'reporter-'));
  writeFileSync(join(d, 'gaps.json'), JSON.stringify(done()));
  const gap = () => spawnSync(process.execPath, [join(HERE, 'outside-guard.mjs'), 'gap', join(d, 'gaps.json'), 'L-meta-801', RP(), d, 'surplus'], { encoding: 'utf8' });
  assert.match(gap().stdout, /REFUSED: .*author's full hash/);   // no in/pr.author_sha256 yet: refused
  writeFileSync(join(d, 'pr.author_sha256'), `${FULL}\n`);   // as the pr mode writes it into the same folder
  const r = spawnSync(process.execPath, [join(HERE, 'outside-guard.mjs'), 'gap', join(d, 'gaps.json'), 'L-meta-801', RP(), d, 'surplus'], { encoding: 'utf8' });
  assert.equal(r.status, 0, r.stdout + r.stderr);
  assert.equal(readFileSync(join(d, 'gap.kind'), 'utf8'), 'surplus\n');
  assert.equal(readFileSync(join(d, 'checker.kind'), 'utf8'), 'check\n');
});
test('reporter: the workflow lists a reporter path from the head, and a reporter path selects kind surplus', () => {
  const wf = readFileSync(join(HERE, '..', 'workflows', 'authoritative.yml'), 'utf8');
  // The two name lines of the HEAD ENTRY block, run as written (jq and bash), on a reporter file list.
  const lines = wf.split('\n').map((l) => l.trim());
  const nameLines = [lines.find((l) => l.startsWith('name=$(jq')), lines.find((l) => l.startsWith('[[ "$name" =~'))];
  const d = mkdtempSync(join(tmpdir(), 'reporter-wf-'));
  writeFileSync(join(d, 'files.json'), JSON.stringify([{ filename: RP() }]));
  const r = spawnSync('bash', ['-c', `set -eu; W=${d}; mkdir -p "$W/api"; cp "$W/files.json" "$W/api/files.json"; ${nameLines.join('\n')}\nprintf '%s' "$name"`], { encoding: 'utf8' });
  assert.equal(r.stdout, RP(), r.stderr);
  // The kind: an empty kind on a reporter path becomes surplus, for this step and the later ones.
  const block = /# REPORTER KIND BEGIN[^\n]*\n([\s\S]*?)# REPORTER KIND END/.exec(wf)?.[1];
  assert.ok(block, 'no REPORTER KIND block in authoritative.yml');
  const kindOf = (kind, file) => {
    const e = join(d, `env-${kind}`); writeFileSync(e, ''); writeFileSync(join(d, 'pr.file'), file);
    const s = spawnSync('bash', ['-c', `set -eu; W=${d}; mkdir -p "$W/in"; cp "$W/pr.file" "$W/in/pr.file"; KIND='${kind}'; GITHUB_ENV=${e}\n${block}\nprintf '%s' "$KIND"`], { encoding: 'utf8' });
    return [s.stdout.split('\n').pop(), readFileSync(e, 'utf8')];
  };
  assert.deepEqual(kindOf('', RP()), ['surplus', 'KIND=surplus\n']);
  assert.deepEqual(kindOf('check', RP()), ['check', '']);
  assert.deepEqual(kindOf('', 'lean/PEqualNP/Outside/L_meta_801.lean'), ['', '']);
});
