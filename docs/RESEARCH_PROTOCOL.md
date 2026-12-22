# ZetaReplay research protocol

For each new scientific or engineering component:

1. Search arXiv and alphaXiv for relevant methods; examine original papers,
   not just summaries. Search public GitHub implementations, model cards,
   and technical documentation from frontier AI companies, academic and
   independent AI labs, and individual researchers.
2. Identify the exact mechanism we can implement or adapt, its assumptions,
   resource requirements, version compatibility, and relevant baselines.
   Record direct links and immutable source or checkpoint revisions when
   possible. Distinguish an inference from a result established in a paper.
3. Freeze an appropriate independent test cohort and matched comparison
   before scoring. Keep calibration, development examples, failed search,
   and held-out evaluation separate. Track potential pretrained-data overlap.
4. Implement the smallest end-to-end experiment that tests the proposed
   mechanism. Record actual verifier outcomes, budgets, wall time, failure
   categories and negative results. Do not substitute retrieval metrics,
   generated proof text, or an unverified claim for kernel acceptance.
5. Retain the code, reproducible configuration, source attribution, compact
   results, and any independently replayable certificates. Update the
   experimental record with the next discriminating experiment.
6. Investigate unconventional approaches as explicit hypotheses with
   controls. For example, masked proof repair, proof-progress prediction,
   and decomposition may all be useful, but a local analogy is not a
   reproduction of the original training or benchmark.

The objective is autonomous mathematical research, not chatbot performance.
Frontier claims require substantially broader and independently checked
evidence than scoped canaries or small textbook subsets. Compare against
strong contemporary systems under clearly stated compute and benchmark
conditions as the infrastructure matures.
