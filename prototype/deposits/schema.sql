-- Platform-owned storage. The AxiomForge program does not know about these
-- tables, row locks, request idempotency keys or the transactional effect log.

CREATE TABLE IF NOT EXISTS deposits (
    id BIGSERIAL PRIMARY KEY,
    owner BIGINT NOT NULL,
    balance BIGINT NOT NULL CHECK (balance >= 0),
    status INT NOT NULL CHECK (status IN (0, 1)),
    -- Platform-private sequence of emitted effects for this aggregate. It is
    -- not visible to the AxiomForge program and is not an optimistic-lock token.
    event_seq BIGINT NOT NULL DEFAULT 0 CHECK (event_seq >= 0),
    CHECK (status = 0 OR balance = 0)
);

CREATE TABLE IF NOT EXISTS operations (
    op_id TEXT PRIMARY KEY,
    deposit_id BIGINT NOT NULL REFERENCES deposits(id),
    kind INT NOT NULL,
    http_status INT NOT NULL,
    response_json TEXT NOT NULL,
    created_at TIMESTAMPTZ NOT NULL DEFAULT now()
);

-- Platform transactional effect log (outbox pattern hidden inside the runtime).
CREATE TABLE IF NOT EXISTS pending_effects (
    id BIGSERIAL PRIMARY KEY,
    event_id TEXT NOT NULL UNIQUE,
    aggregate_id BIGINT NOT NULL REFERENCES deposits(id),
    aggregate_version BIGINT NOT NULL,
    event_kind INT NOT NULL,
    event_type TEXT NOT NULL,
    amount BIGINT NOT NULL,
    payload TEXT NOT NULL,
    status TEXT NOT NULL DEFAULT 'NEW' CHECK (status IN ('NEW', 'SENT')),
    created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
    sent_at TIMESTAMPTZ,
    UNIQUE (aggregate_id, aggregate_version)
);

CREATE INDEX IF NOT EXISTS pending_effects_new_idx ON pending_effects (status, id);

CREATE TABLE IF NOT EXISTS processed_events (
    event_id TEXT PRIMARY KEY,
    aggregate_id BIGINT NOT NULL,
    aggregate_version BIGINT NOT NULL,
    event_type TEXT NOT NULL,
    amount BIGINT NOT NULL,
    processed_at TIMESTAMPTZ NOT NULL DEFAULT now()
);

CREATE TABLE IF NOT EXISTS consumer_stats (
    id INT PRIMARY KEY,
    deliveries BIGINT NOT NULL DEFAULT 0,
    duplicates BIGINT NOT NULL DEFAULT 0,
    processed BIGINT NOT NULL DEFAULT 0
);

INSERT INTO consumer_stats (id, deliveries, duplicates, processed)
VALUES (1, 0, 0, 0)
ON CONFLICT (id) DO NOTHING;

CREATE TABLE IF NOT EXISTS projected_deposits (
    deposit_id BIGINT PRIMARY KEY,
    owner BIGINT NOT NULL,
    balance BIGINT NOT NULL CHECK (balance >= 0),
    event_seq BIGINT NOT NULL CHECK (event_seq >= 0),
    status INT NOT NULL CHECK (status IN (0, 1)),
    CHECK (status = 0 OR balance = 0)
);
