#!/usr/bin/env bash
source ../common.sh
./clean.sh

# Tests how `require` revisions and versions pick the commit of a Git dependency,
# and that keys Lake does not read in a `lakefile.toml` produce warnings.
# https://github.com/leanprover/lean4/issues/6482

echo "# SETUP"
mkdir -p work/dep work/root
pushd work/dep
printf 'name = "dep"\n' > lakefile.toml
init_git
git tag v1
REV_V1=$(git rev-parse HEAD)
echo B > extra.txt
git add extra.txt
git commit -q -m "after v1"
REV_MASTER=$(git rev-parse HEAD)
popd
DEP_URL="file://$(pwd)/work/dep"
cd work/root

# Writes a `lakefile.toml` whose `[[require]]` for `dep` has the given body (starting on line 5)
require_toml() {
  rm -rf .lake lake-manifest.json lakefile.lean
  printf 'name = "root"\n\n[[require]]\nname = "dep"\n%s\n' "$1" > lakefile.toml
}

# Writes a `lakefile.lean` with the given `require` declaration
require_lean() {
  rm -rf .lake lake-manifest.json lakefile.toml
  printf 'import Lake\nopen Lake DSL\npackage root\n%s\n' "$1" > lakefile.lean
}

manifest_rev() {
  jq -r '.packages[] | select(.name == "dep") | .rev' lake-manifest.json
}

echo "# TESTS"

# Control: `rev` pins the tag, with no warnings
require_toml "git = \"$DEP_URL\"
rev = \"v1\""
lake_out update --keep-toolchain
test_exp "$(manifest_rev)" = "$REV_V1"
no_match_text "warning: lakefile.toml" produced.out

# Control: no revision follows the default branch
require_toml "git = \"$DEP_URL\""
lake_out update --keep-toolchain
test_exp "$(manifest_rev)" = "$REV_MASTER"

# A `rev` inside a `git` table pins the tag (it used to be dropped)
require_toml "git = {url = \"$DEP_URL\", rev = \"v1\"}"
lake_out update --keep-toolchain
test_exp "$(manifest_rev)" = "$REV_V1"

# A Git version (`git#<rev>` / `@ git <rev>`) is the revision of a `git` source that has none
require_toml "git = \"$DEP_URL\"
version = \"git#v1\""
lake_out update --keep-toolchain
test_exp "$(manifest_rev)" = "$REV_V1"
require_lean "require dep @ git \"v1\" from git \"$DEP_URL\""
lake_out update --keep-toolchain
test_exp "$(manifest_rev)" = "$REV_V1"
# ... and the manifest is then up to date
test_not_out "out of date" env true

# A revision in the source wins over a Git version
require_lean "require dep @ git \"v1\" from git \"$DEP_URL\" @ \"master\""
lake_out update --keep-toolchain
test_exp "$(manifest_rev)" = "$REV_MASTER"

# A version range cannot select a revision of a Git dependency, so Lake says so
require_toml "git = \"$DEP_URL\"
version = \"=1.0.0\""
test_out "dep: version range '=1.0.0' is only resolved for Reservoir dependencies" update --keep-toolchain
test_exp "$(manifest_rev)" = "$REV_MASTER"
require_lean "require dep @ \"=1.0.0\" from git \"$DEP_URL\""
test_out "dep: version range '=1.0.0' is only resolved for Reservoir dependencies" update --keep-toolchain
# ... but not when a revision is also given
require_toml "git = \"$DEP_URL\"
rev = \"v1\"
version = \"=1.0.0\""
test_not_out "version range" update --keep-toolchain
test_exp "$(manifest_rev)" = "$REV_V1"

# An invalid version on a Git dependency points at `rev`
require_toml "git = \"$DEP_URL\"
version = \"v1\""
test_err "use \`rev\` instead" update --keep-toolchain
match_text "invalid dependency version constraint" produced.out

# Keys Lake does not read are reported
require_toml "git = \"$DEP_URL\"
revision = \"v1\""
test_out "warning: lakefile.toml:6:11: require \`dep\`: unknown key \`revision\` is ignored" update --keep-toolchain
test_exp "$(manifest_rev)" = "$REV_MASTER"
require_toml "git = {url = \"$DEP_URL\", branch = \"v1\"}"
test_out "require \`dep\`: git: unknown key \`branch\` is ignored" update --keep-toolchain
require_toml "path = \"../dep\"
git = \"$DEP_URL\"
rev = \"v1\"
subDir = \"x\""
test_out "require \`dep\`: \`path\` is used as the source, so \`git\` is ignored" update --keep-toolchain
match_text "require \`dep\`: \`rev\` is ignored for a \`path\` dependency" produced.out
match_text "require \`dep\`: \`subDir\` is ignored for a \`path\` dependency" produced.out
rm -rf .lake lake-manifest.json lakefile.lean
cat > lakefile.toml <<EOF
name = "root"
defaultTarget = "Root"

[[lean_lib]]
name = "Root"
root = "Root"

[[requires]]
name = "dep"
git = "$DEP_URL"
EOF
test_out "warning: lakefile.toml:2:16: package: unknown key \`defaultTarget\` is ignored" translate-config lean out.lean
match_text "warning: lakefile.toml:6:7: lean_lib \`Root\`: unknown key \`root\` is ignored" produced.out
match_text "package: unknown key \`requires\` is ignored" produced.out
