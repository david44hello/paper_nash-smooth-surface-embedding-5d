# Cryptographic Timestamp Proof — paper_nash-smooth-surface-embedding-5d (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_nash-smooth-surface-embedding-5d (v3)`
- **Proof Package Generated:** `2026-12-23 03:36:08 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `453c3b8fd4bdb9ccc99484b383027803ef7efc67071ce6c845b6221ecc6ab366`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:36:03 UTC** (signed by DigiCert, serial `0x50AA948BB7C523A92938B5685A94FE01`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:36 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `nash_smooth_surface_embedding_5d_v3.pdf` | 503,997 | `7c10daa443ab97567eae40c9e976582225d5a2c43a03bc2769741e7eb9539374` |
| `nash_smooth_surface_embedding_5d_v3_source.zip` | 26,895 | `395fbe17904e43f9e6ed248f034523fdab0920c25af2b9905e349c34a0b6044f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `453c3b8fd4bdb9ccc99484b383027803ef7efc67071ce6c845b6221ecc6ab366`) at **`2026-12-23 03:36:03 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `nash_smooth_surface_embedding_5d_v3.pdf.tsr` certifies `nash_smooth_surface_embedding_5d_v3.pdf` (SHA-256 `7c10daa443ab97567eae40c9e976582225d5a2c43a03bc2769741e7eb9539374`) at **`2026-12-23 03:36:02 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `453c3b8fd4bdb9ccc99484b383027803ef7efc67071ce6c845b6221ecc6ab366`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `nash_smooth_surface_embedding_5d_v3.pdf.ots` certifies `nash_smooth_surface_embedding_5d_v3.pdf` (SHA-256 `7c10daa443ab97567eae40c9e976582225d5a2c43a03bc2769741e7eb9539374`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548884
- **GitHub:** https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548884`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_nash-smooth-surface-embedding-5d (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `nash_smooth_surface_embedding_5d_v3.pdf` and `nash_smooth_surface_embedding_5d_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
