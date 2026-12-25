# Isolated Harbor proof runtime

This is a separate validation step from the [20-task local proof audit](../repo2rl-lean-multistep). A local trusted proof verifier does not by itself establish agent isolation. The local Dot computer has no Docker daemon, socket or executable. Harbor 0.28.0 is installed and parsed all 20 task definitions locally; its dry-run stopped at the missing Docker runtime. We do not claim a local container was run.

## Minimal build context

`python -m rl_env.container.prepare` validates the exact pinned upstream revision, dependency manifest, package Git revisions and Lean compiler version. It stages only the executable, required compiled standard-library and locked Mathlib dependency artifacts, the single compiled `Lib.Speed` prelude, and available license notices. It does not include the RH source checkout, `.git`, GridPaths source, or compiled target module, and embeds no model credentials or hidden solution. The local payload was approximately 5.9 GB with 39,787 checked files. Lean executed the real multi-step episode from this relocated payload and rejected importing the missing target module. See [local evidence](local.json). That is relocation validation, not container isolation.

A Docker base built from this context installs Git and Python for the Harbor harness and creates two unprivileged accounts: `learner` and `leanproof`. The agent receives its visible statement and writable proof artifact, but not the private test contract or oracle. Harbor's separate verifier receives only `proof.txt` from the learner. The trusted root grader holds the private context and reward location; when a candidate passes the bounded grammar, it runs Lean as `leanproof`, not root. The source under test and the runtime remain root-owned. The test script makes verifier and reward directories root-only. No live model/API credentials are needed by oracle and no-op controls.

This is a layered defense for **restricted proof episodes**, not a claim that the lexical grammar is a complete Lean security parser or that arbitrary Lean code is safe.

## Container verification

The branch-scoped [GitHub Actions workflow](../../.github/workflows/harbor-isolation.yml) uses a standard public-repository runner (GitHub documents standard hosted runners as free for public repositories). It installs the pinned Lean archive with SHA-256 check, builds the pinned source/dependencies, installs Harbor 0.28.0, stages the minimal context, and builds a local Docker image. It records the actual base digest and image ID; no image or dataset is pushed to any registry. The temporary source checkout and cache are removed after staging/export to avoid unnecessary storage.

It then builds a single genuine multi-step task (`eq_row`), runs direct non-root no-network checks for the agent boundary, and executes actual Harbor no-op and oracle trials with separate verifier environments. Both must produce verified receipts with the same task checksum, no trial exception and the expected rewards 0 and 1. Only the small sanitized evidence JSON is uploaded with short retention. A missing or failed container run is a blocker, not a completed check.

The task bundle uses the [Harbor separated verifier](https://docs.harborframework.com/tasks/verifier) and [artifact contract](https://docs.harborframework.com/tasks/artifacts), and the [Repo2RLEnv quality guide](https://huggingface.github.io/Repo2RLEnv/concepts/quality/). No paid remote sandbox is required. The workflow status and receipt, not the existence of the recipe, determine whether actual container validation succeeded.

On a disposable standard Linux runner with Docker installed and RUNNER_TEMP provided:

```sh
bash scripts/harbor_isolation_ci.sh
```

No new model training or unrestricted learner execution is performed in this stage.
