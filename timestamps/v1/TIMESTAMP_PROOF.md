# Cryptographic Timestamp Proof — paper_nash-smooth-surface-embedding-5d (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_nash-smooth-surface-embedding-5d (v1)`
- **Proof Package Generated:** `2026-12-20 05:16:31 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `77263e393d18a9ba450d6cbb3042a0545c8119a6d3c92a6ccd199c71cff3d1d4`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 05:16:25 UTC** (signed by DigiCert, serial `0x991B8448CCFCD99516EF490149085906`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 05:16 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `nash_smooth_surface_embedding_5d_v1.pdf` | 468,388 | `be1ec40213d4daebe9a9dcca582cad13267862c3b40091e0d4af7e6bcbfee92e` |
| `nash_smooth_surface_embedding_5d_v1_source.zip` | 25,810 | `dedc9c45b5d67b71d9c6896fe524d110b9058f015fde6836682532492fdaede6` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `77263e393d18a9ba450d6cbb3042a0545c8119a6d3c92a6ccd199c71cff3d1d4`) at **`2026-12-20 05:16:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `nash_smooth_surface_embedding_5d_v1.pdf.tsr` certifies `nash_smooth_surface_embedding_5d_v1.pdf` (SHA-256 `be1ec40213d4daebe9a9dcca582cad13267862c3b40091e0d4af7e6bcbfee92e`) at **`2026-12-20 05:16:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `77263e393d18a9ba450d6cbb3042a0545c8119a6d3c92a6ccd199c71cff3d1d4`) — **Pending Bitcoin confirmation — submitted 2026-12-20 05:16 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `nash_smooth_surface_embedding_5d_v1.pdf.ots` certifies `nash_smooth_surface_embedding_5d_v1.pdf` (SHA-256 `be1ec40213d4daebe9a9dcca582cad13267862c3b40091e0d4af7e6bcbfee92e`) — **Pending Bitcoin confirmation — submitted 2026-12-20 05:16 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25439184
- **GitHub:** https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25439184`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_nash-smooth-surface-embedding-5d (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `nash_smooth_surface_embedding_5d_v1.pdf` and `nash_smooth_surface_embedding_5d_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
