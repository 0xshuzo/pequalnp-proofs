// node --test .github/scripts/outside-guard.value-surplus.test.mjs
// SURPLUS ON A CHECKED VALUE STEP (drain owner ruling 6b15b6048f4a): a value file V_<gap>__k<k>.lean turned away because
// another proof of the value landed first is judged by a run of kind surplus against the CHECKED entry's template with
// k put in, never landed. The file may already be on main (same k): the pull request then shows it as modified, which is
// taken only for kind surplus on a checked value row whose file is that path.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { checkPr, checkGap } from './outside-guard.mjs';
import { pullVerdict, LeftOut } from './land-by-push.mjs';

const HERE = dirname(fileURLToPath(import.meta.url));
const VT = 'Size.AtMost f @@VALUE@@ ∧\n  ¬ Size.AtMost f (@@VALUE@@ - 1)';
const VF = (k) => `lean/PEqualNP/Outside/V_meta_700__k${k}.lean`;
const pick700 = (x) => x.id === 'L-meta-700';
const ME = createHash('sha256').update('someone').digest('hex');   // the author's full hash (pr.author_sha256)
const OTHER = createHash('sha256').update('another').digest('hex');
const row = { id: 'L-meta-700', kind: 'value', template: VT, value_holes: 2, value_max: 12, imports: ['PEqualNP.Defs'] };
const vdone = (more = {}) => ({ gaps: [], checked: [{ ...row, file: VF(6), module: 'PEqualNP.Outside.V_meta_700__k6', lease_holders: [OTHER, ME], ...more }], withdrawn: {} });
const vopen = { gaps: [row], checked: [], withdrawn: {} };
const blob = 'b'.repeat(40);
const pr = { state: 'open', base: { repo: { full_name: 'o/r' }, ref: 'main' }, head: { sha: 'a'.repeat(40) }, user: { login: 'someone' }, changed_files: 1 };
const prOf = (file, status, kind) => checkPr(pr, [{ filename: file, status, sha: blob }], { tree: [{ path: file, type: 'blob', mode: '100644', sha: blob, size: 60 }] }, 'o/r', 'main', kind);
const NO_TEMPLATE = 'the desk gives no template for the checked value step L-meta-700, so no second file of it is judged';

test('value surplus: a V_ file of a CHECKED value row is judged against the checked template with k put in', () => {
  assert.deepEqual(checkGap(vdone(), pick700, VF(6), 'surplus', ME), { id: 'L-meta-700', statement: 'Size.AtMost f 6 ∧\n  ¬ Size.AtMost f (6 - 1)', imports: ['PEqualNP.Defs'], kind: 'surplus', value: 6 });
});
test('value surplus: the account must have held the step\'s lease (lease_holders, full hashes; fail closed)', () => {
  const say = 'this account held no lease on the step L-meta-700 on our record, so its value file is not judged';
  assert.equal(checkGap(vdone({ lease_holders: [ME] }), pick700, VF(6), 'surplus', ME).kind, 'surplus');
  assert.throws(() => checkGap(vdone({ lease_holders: [OTHER] }), pick700, VF(6), 'surplus', ME), (e) => e.message === say);
  assert.throws(() => checkGap(vdone({ lease_holders: undefined }), pick700, VF(6), 'surplus', ME), (e) => e.message === say);
  assert.throws(() => checkGap(vdone({ lease_holders: 'x' }), pick700, VF(6), 'surplus', ME), (e) => e.message === say);
  assert.throws(() => checkGap(vdone({ lease_holders: [ME.slice(0, 8)] }), pick700, VF(6), 'surplus', ME.slice(0, 8)), (e) => e.message === say);
  assert.throws(() => checkGap(vdone({ lease_holders: [ME.slice(0, 8)] }), pick700, VF(6), 'surplus', ME), (e) => e.message === say);
  assert.throws(() => checkGap(vdone({ lease_holders: [ME.toUpperCase()] }), pick700, VF(6), 'surplus', ME), (e) => e.message === say);
  assert.throws(() => checkGap(vdone(), pick700, VF(6), 'surplus'), (e) => e.message === say);   // no author hash at hand
});
test('value surplus: k is pinned to the k of the proof on record', () => {
  assert.equal(checkGap(vdone(), pick700, VF(6), 'surplus', ME).value, 6);
  for (const k of [5, 7, 0]) assert.throws(() => checkGap(vdone(), pick700, VF(k), 'surplus', ME), (e) => e.message === 'a second value file of a checked step must claim the same value k=6 as the proof on record', String(k));
  assert.throws(() => checkGap(vdone({ file: 'lean/PEqualNP/Outside/L_meta_700.lean' }), pick700, VF(6), 'surplus', ME), /names no value file of its own/);
});
test('value surplus: an OPEN value row stays kind check; surplus is refused there', () => {
  assert.equal(checkGap(vopen, pick700, VF(6), 'check').kind, 'check');
  assert.throws(() => checkGap(vopen, pick700, VF(6), 'surplus'), /is a value step; it is judged only by a run of kind check, not surplus/);
});
test('value surplus: a checked entry without template, value_holes or value_max refuses', () => {
  for (const miss of ['template', 'value_holes', 'value_max'])
    assert.throws(() => checkGap(vdone({ [miss]: undefined }), pick700, VF(6), 'surplus', ME), (e) => e.message === NO_TEMPLATE, miss);
  assert.throws(() => checkGap(vdone({ template: '  ' }), pick700, VF(6), 'surplus', ME), (e) => e.message === NO_TEMPLATE);
});
test('value surplus: k above value_max, or a malformed numeral, refuses', () => {
  // the proof on record at k=13 (a desk row out of step with its bound): valueGap's bound still refuses
  assert.throws(() => checkGap(vdone({ file: VF(13) }), pick700, VF(13), 'surplus', ME), /the value 13 is above the bound of gap L-meta-700/);
  assert.throws(() => checkGap(vdone(), pick700, 'lean/PEqualNP/Outside/V_meta_701__k6.lean', 'surplus', ME), /not the file of value 6 of gap L-meta-700/);
});
test('value surplus: the ordinary check of a checked value step still gives the already CHECKED sentence', () => {
  assert.throws(() => checkGap(vdone(), pick700, VF(6), 'check'), /L-meta-700 is already CHECKED/);
});
test('value surplus: a MODIFIED file passes the pull-request check only for kind surplus and a V_ file', () => {
  assert.equal(prOf(VF(6), 'modified', 'surplus').status, 'modified');
  assert.equal(prOf(VF(6), 'added', 'surplus').status, 'added');
  for (const k of [undefined, 'check', 'refute', 'reduce']) assert.throws(() => prOf(VF(6), 'modified', k), /the file must be added, not modified/, String(k));
  assert.throws(() => prOf('lean/PEqualNP/Outside/L_meta_801.lean', 'modified', 'surplus'), /the file must be added, not modified/);
  assert.throws(() => prOf(VF(6), 'removed', 'surplus'), /the file must be added, not removed/);
});
test('value surplus: a MODIFIED file is judged only on a checked value row whose file is that path', () => {
  assert.equal(checkGap(vdone(), pick700, VF(6), 'surplus', ME, 'modified').kind, 'surplus');
  assert.throws(() => checkGap(vdone(), pick700, VF(7), 'surplus', ME, 'modified'), /must claim the same value k=6/);
  assert.throws(() => checkGap(vopen, pick700, VF(6), 'check', undefined, 'modified'), /the file must be added, not modified/);
  assert.throws(() => checkGap(vopen, pick700, VF(6), 'surplus', undefined, 'modified'), /the file must be added, not modified/);
  const sdone = { gaps: [], checked: [{ id: 'L-meta-801', file: 'lean/PEqualNP/Outside/L_meta_801.lean', statement: 'True', imports: [] }], withdrawn: {} };
  assert.throws(() => checkGap(sdone, (x) => x.id === 'L-meta-801', 'lean/PEqualNP/Outside/L_meta_801.lean', 'surplus', undefined, 'modified'), /the file must be added, not modified/);
});
test('value surplus: the pr and gap modes carry the status through the folder', () => {
  const d = mkdtempSync(join(tmpdir(), 'value-surplus-'));
  const guard = (...a) => spawnSync(process.execPath, [join(HERE, 'outside-guard.mjs'), ...a], { encoding: 'utf8' });
  writeFileSync(join(d, 'gaps.json'), JSON.stringify(vdone()));
  writeFileSync(join(d, 'pr.status'), 'modified\n');
  let r = guard('gap', join(d, 'gaps.json'), 'L-meta-700', VF(6), d, 'surplus');
  assert.equal(r.status, 1); assert.match(r.stdout, /^REFUSED: this account held no lease/);   // no pr.author_sha256 yet
  writeFileSync(join(d, 'pr.author_sha256'), `${ME}\n`);   // as the pr mode writes it
  r = guard('gap', join(d, 'gaps.json'), 'L-meta-700', VF(7), d, 'surplus');
  assert.equal(r.status, 1); assert.match(r.stdout, /^REFUSED: a second value file of a checked step must claim the same value k=6/);
  r = guard('gap', join(d, 'gaps.json'), 'L-meta-700', VF(6), d, 'surplus');
  assert.equal(r.status, 0, r.stdout + r.stderr);
  assert.equal(readFileSync(join(d, 'gap.kind'), 'utf8'), 'surplus\n');
  assert.equal(readFileSync(join(d, 'checker.kind'), 'utf8'), 'check\n');
  assert.equal(readFileSync(join(d, 'statement.txt'), 'utf8'), 'Size.AtMost f 6 ∧\n  ¬ Size.AtMost f (6 - 1)');
});
test('value surplus: the lander leaves out a pull request that modifies a file (only ADDED lands)', () => {
  const e = { pr: '5', head: 'a'.repeat(40), step: 'L-meta-700', path: VF(6), blob, login: 'someone' };
  assert.throws(() => pullVerdict(e, { state: 'OPEN', head: e.head, files: 1, type: 'MODIFIED', path: VF(6), blob }), (x) => x instanceof LeftOut && /does not add exactly the listed file/.test(x.message));
});
test('value surplus: the workflow hands the run\'s kind to the pr mode', () => {
  const wf = readFileSync(join(HERE, '..', 'workflows', 'authoritative.yml'), 'utf8');
  assert.match(wf, /guard pr "\$W\/api\/pr\.json" "\$W\/api\/files\.json" "\$W\/api\/entry\.lstree" \\\n\s+"\$GITHUB_REPOSITORY" "\$DEFAULT_BRANCH" "\$W\/in" "\$\{KIND:-check\}"/);
});
