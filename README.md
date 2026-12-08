# Legacy P vs NP workspace recovery

This branch preserves local proof changes and historical project files from the December 1 coordinator workspace. It has its own history on the user's fork.

Each worktree manifest identifies its original name, branch or detached revision, base commit, and sparse checkout patterns where present. To recover a checkout, start at that base commit in the proof repository. Apply the staged entries to the Git index, including staged deletions, using the recorded mode and blob. Staged file contents live under `worktrees/<name>/staged/`. Apply working file entries from `worktrees/<name>/working/` to the working tree and remove the paths in `deleted_from_working`. A mode of 120000 records a symlink target as file contents. A mode of 100755 denotes an executable. A tracked working copy that matches its staged version is already represented by the index. Git branches in the original repository retain their commits independently of these changes.

Historical scratch and validation archives, when present, use the original folder name and a numbered tar.gz part. Extract each part under the matching folder in scratch or the validation area. Auxiliary worktree manifests follow the same convention as the primary worktrees. Private working state stays in the original workspace.
