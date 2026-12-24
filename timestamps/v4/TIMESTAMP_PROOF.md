# Cryptographic Timestamp Proof — paper_nash-smooth-surface-embedding-5d (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_nash-smooth-surface-embedding-5d (v4)`
- **Proof Package Generated:** `2026-12-24 18:00:46 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8c2d7b307ba96c2fbf7ccde8e385f31432109fb225f0e9c396ecb3a1b9577a8e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 18:00:40 UTC** (signed by DigiCert, serial `0x200C7D2130A9722949F46CD0EFE941A5`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 18:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `nash_smooth_surface_embedding_5d_v4.pdf` | 593,254 | `f092dc014aa3d924c99ee179222efaa62b2343d41903d19d5759b4c1263b1a4d` |
| `nash_smooth_surface_embedding_5d_v4.tex` | 116,034 | `e6f15748402654f8df4abd53fa9bd1849de6ba292286fb7fb938371ba831d304` |
| `nash_smooth_surface_embedding_5d_v4_source.zip` | 39,948 | `58dcc07110b8f3daed0ec8d214a7880c9ce0ea30bfc983fcbf14fc0a8a100fed` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8c2d7b307ba96c2fbf7ccde8e385f31432109fb225f0e9c396ecb3a1b9577a8e`) at **`2026-12-24 18:00:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `nash_smooth_surface_embedding_5d_v4.pdf.tsr` certifies `nash_smooth_surface_embedding_5d_v4.pdf` (SHA-256 `f092dc014aa3d924c99ee179222efaa62b2343d41903d19d5759b4c1263b1a4d`) at **`2026-12-24 18:00:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8c2d7b307ba96c2fbf7ccde8e385f31432109fb225f0e9c396ecb3a1b9577a8e`) — **Pending Bitcoin confirmation — submitted 2026-12-24 18:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `nash_smooth_surface_embedding_5d_v4.pdf.ots` certifies `nash_smooth_surface_embedding_5d_v4.pdf` (SHA-256 `f092dc014aa3d924c99ee179222efaa62b2343d41903d19d5759b4c1263b1a4d`) — **Pending Bitcoin confirmation — submitted 2026-12-24 18:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25607909
- **GitHub:** https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25607909`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_nash-smooth-surface-embedding-5d`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_nash-smooth-surface-embedding-5d (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `nash_smooth_surface_embedding_5d_v4.pdf` and `nash_smooth_surface_embedding_5d_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
