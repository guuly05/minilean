# Contributing

Install Elan and use the toolchain pinned in `lean-toolchain`. From the root,
run `lake build` and check the examples with `bash scripts/check-examples.sh`.
The script requires Bash. You can also run each example with
`lake exe minilean examples/identity.ml`.

Read the [architecture](docs/architecture.md) and [grammar](docs/grammar.md)
before changing the checker or source syntax. Include examples for new rules
and update the soundness proofs when checker behavior changes. Keep reusable
library developments in `MiniLean/Library`.

Open a pull request against `main` describing the change and the commands you
ran. GitHub runs the build and example checks on pull requests. Release tags
use the version in `lakefile.toml` with a `v` prefix. The release workflow
checks the version and examples before publishing the GitHub release.
