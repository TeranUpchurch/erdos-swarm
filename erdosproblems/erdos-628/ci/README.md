# Old CircleCI config (#628)

`circleci-config.yml` is the CircleCI configuration from the old `circleci-project-setup` branch. It kernel-checks the Lean files #81–#87 in `work/628/`. It's kept here, not in `.circleci/`, because on `main` CircleCI would run it on every push. To use it again, copy it to `.circleci/config.yml` on a branch or commit that should trigger CircleCI.
