ARG BASE_IMAGE=python:3.12-slim-bookworm
FROM ${BASE_IMAGE}
RUN apt-get update && apt-get install --no-install-recommends -y git bash ca-certificates \
    && rm -rf /var/lib/apt/lists/* \
    && useradd --create-home --shell /bin/bash learner \
    && useradd --create-home --shell /usr/sbin/nologin leanproof
COPY --chown=0:0 lean/ /opt/lean/
COPY --chown=0:0 context/ /opt/zr-context/
# Mathlib cache archives can contain owner-only compiled artifacts. Make the
# immutable dependency closure readable to both non-root execution identities.
RUN chmod -R a+rX,go-w /opt/lean /opt/zr-context
ENV PATH="/opt/lean/bin:/usr/local/bin:/usr/bin:/bin" LC_ALL=C.UTF-8
WORKDIR /workspace
RUN /opt/lean/bin/lean --version \
    && test ! -e /opt/zr-context/prelude/New \
    && test ! -e /tests/task.json \
    && test ! -e /solution/solve.sh \
    && test ! -e /workspace/.git
