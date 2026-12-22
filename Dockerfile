# The build context is prepared from verified release assets by scripts/release/container.ts.
FROM gcr.io/distroless/cc-debian13:nonroot@sha256:147226966a55b5d45e282d5c504872f2b0abcc2ef2a3a7eba44f8e175f872bdd

COPY --chown=65532:65532 dirs/ /
COPY --chmod=0555 talia /usr/local/bin/talia
COPY --chmod=0444 LICENSE-APACHE LICENSE-MIT THIRD-PARTY-NOTICES.txt /usr/share/doc/talia/
ENV HOME=/home/nonroot XDG_CACHE_HOME=/home/nonroot/.cache
USER 65532:65532
WORKDIR /work
ENTRYPOINT ["/usr/local/bin/talia"]
