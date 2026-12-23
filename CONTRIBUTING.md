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

## Pull requests and branch protection

Every pull request runs `minilean-pr-check` in GitHub Actions. It builds the
project and checks the examples, diagnostics, and editor files. Pull requests
into `main` must pass that check and be up to date with `main` before merging.
Direct pushes, force pushes, and deletion of `main` are disabled. The rule also
applies to administrators. The rule currently requires no approving reviews.

The repository administrator can inspect or restore the policy stored in
`.github/main-protection.json` with the GitHub CLI.

```sh
gh api repos/guuly05/minilean/branches/main/protection
gh api --method PUT repos/guuly05/minilean/branches/main/protection --input .github/main-protection.json
```

The required check is bound to the GitHub Actions app. Repository administrators
can change the protection settings through GitHub.
