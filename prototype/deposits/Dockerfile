# Build AxiomForge on Linux, verify/compile the service and projection
# handlers, and ship them as native binaries with no VM.
FROM rust:1.98-bookworm AS builder

RUN apt-get update \
    && apt-get install -y --no-install-recommends z3 \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /src
COPY Cargo.toml Cargo.lock rust-toolchain.toml ./
COPY src ./src
COPY examples ./examples
RUN cargo build --release --locked --bin axiom

COPY prototype/deposits/service.ax /build/service.ax
COPY prototype/deposits/projection.ax /build/projection.ax
RUN /src/target/release/axiom compile /build/service.ax \
      --z3 /usr/bin/z3 --time-ms 180000 --out /build/deposit-service \
    && chmod +x /build/deposit-service
RUN /src/target/release/axiom compile /build/projection.ax \
      --z3 /usr/bin/z3 --time-ms 180000 --out /build/deposit-projection \
    && chmod +x /build/deposit-projection

FROM debian:bookworm-slim

RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /app
COPY --from=builder /build/deposit-service /app/deposit-service
COPY --from=builder /build/deposit-projection /app/deposit-projection
COPY prototype/deposits/schema.sql /app/schema.sql

ENV AXIOM_SERVICE_BACKEND=postgres \
    DATABASE_URL=postgresql://deposit:deposit@postgres:5432/deposits \
    AXIOM_SERVICE_NAMESPACE=deposits \
    KAFKA_BOOTSTRAP=kafka:9092 \
    KAFKA_TOPIC=deposit.events \
    AXIOM_SERVICE_ADDR=0.0.0.0:8080 \
    AXIOM_PG_WAIT_MS=60000

ENTRYPOINT ["/app/deposit-service"]
CMD ["api"]
