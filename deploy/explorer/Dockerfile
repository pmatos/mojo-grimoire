# The run service of the published explorer, scripts/explorer_service.py
# (docs/decisions/conformance-explorer.md#the-run-service). Built from the
# repository's root by .github/workflows/explorer-service.yml, which first
# builds the model with scripts/build-lean.sh; the context holds only what
# .dockerignore lets through.
FROM ubuntu:24.04@sha256:541f4bc68ba6724c7bbf055e3f8e9fd1be134f690a5521a22e7904249ed82f09

RUN apt-get update \
    && apt-get install -y --no-install-recommends bubblewrap ca-certificates curl gcc git libc6-dev python3 python3-venv \
    && rm -rf /var/lib/apt/lists/*

# bubblewrap is the sandbox of each run (scripts/explorer_sandbox.py).
# install-mojo.sh needs uv; the compiler links with gcc.
RUN python3 -m venv /opt/uv \
    && /opt/uv/bin/pip install --no-cache-dir uv==0.11.32 \
    && ln -s /opt/uv/bin/uv /usr/local/bin/uv

# The pinned compiler, as every other user of the repository installs it.
# install-mojo.sh finds the repository with git, so its copy here is one.
WORKDIR /srv/grimoire
COPY scripts/install-mojo.sh scripts/
RUN git init -q . && scripts/install-mojo.sh /opt/mojo-ref && rm -rf /opt/mojo-ref/wheels .git

COPY lean/.lake/build/bin/mojo-grimoire lean/.lake/build/bin/mojo-grimoire
COPY scripts/ scripts/
COPY tests/conformance/ tests/conformance/
COPY docs/conformance/ docs/conformance/

# Runs as nobody, who can write only to /tmp; the driver's home is
# read-only to it. So the compiler's cache goes to a path relative to the
# directory that a build runs in, which each run has to itself and which is
# removed after it: no visitor's program can change what another's build reads.
ENV MOJO=/opt/mojo-ref/mojo MOJO_GRIMOIRE_CACHE_DIR=.mojo-cache HOME=/tmp PORT=8080
USER 65534:65534
EXPOSE 8080
CMD ["python3", "scripts/explorer_service.py"]
