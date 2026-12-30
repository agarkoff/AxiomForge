# Build AxiomForge on Linux, verify/compile the domain program, and build the
# native Rust platform runtime (HTTP, PostgreSQL, Kafka).
FROM rust:1.98-bookworm AS builder

RUN apt-get update \
    && apt-get install -y --no-install-recommends cmake z3 \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /src
COPY Cargo.toml Cargo.lock rust-toolchain.toml ./
COPY src ./src
RUN cargo build --release --locked --bin axiom

COPY prototype/deposits/core.ax /build/core.ax
RUN /src/target/release/axiom compile /build/core.ax --z3 /usr/bin/z3 --out /build/deposit_core \
    && chmod +x /build/deposit_core

WORKDIR /platform
COPY prototype/deposits/platform-rs/Cargo.toml prototype/deposits/platform-rs/Cargo.lock ./
COPY prototype/deposits/platform-rs/src ./src
RUN cargo build --release --locked --bin deposit-platform

FROM debian:bookworm-slim

RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates libssl3 zlib1g \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /app
COPY --from=builder /build/deposit_core /app/deposit_core
COPY --from=builder /platform/target/release/deposit-platform /app/deposit-platform
COPY prototype/deposits/schema.sql /app/schema.sql

ENV CORE_BIN=/app/deposit_core \
    KAFKA_BOOTSTRAP=kafka:9092 \
    KAFKA_TOPIC=deposit.events

ENTRYPOINT ["/app/deposit-platform"]
CMD ["api"]
