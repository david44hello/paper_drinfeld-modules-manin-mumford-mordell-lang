# Cryptographic Timestamp Proof — paper_drinfeld-modules-manin-mumford-mordell-lang (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_drinfeld-modules-manin-mumford-mordell-lang (v5)`
- **Proof Package Generated:** `2026-12-29 19:36:07 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `7ca35f29324d9d709527b0cda55424fc0996b1c986b9bf1e7dde0950eb4898d2`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-29 19:36:01 UTC** (signed by DigiCert, serial `0xEC915CB8AB0AE9144D853CF7AFFDE910`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-29 19:36 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `drinfeld_modules_manin_mumford_mordell_lang_v5.pdf` | 701,619 | `63f3f99be93c0b2067d3a2e6b21a8c2266eeab4c632abd2430cbc855fe7ef904` |
| `drinfeld_modules_manin_mumford_mordell_lang_v5.tex` | 112,897 | `c9dcd30c2a7ffb6c5fc4a6cb6eb89c33b91cc7379d32d4cb006dbab956154b03` |
| `drinfeld_modules_manin_mumford_mordell_lang_v5_source.zip` | 111,111 | `0782aac24f8974589d30c293643e4dee464baed480bfdfe8704debd85925b959` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `7ca35f29324d9d709527b0cda55424fc0996b1c986b9bf1e7dde0950eb4898d2`) at **`2026-12-29 19:36:01 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `drinfeld_modules_manin_mumford_mordell_lang_v5.pdf.tsr` certifies `drinfeld_modules_manin_mumford_mordell_lang_v5.pdf` (SHA-256 `63f3f99be93c0b2067d3a2e6b21a8c2266eeab4c632abd2430cbc855fe7ef904`) at **`2026-12-29 19:36:01 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `7ca35f29324d9d709527b0cda55424fc0996b1c986b9bf1e7dde0950eb4898d2`) — **Pending Bitcoin confirmation — submitted 2026-12-29 19:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `drinfeld_modules_manin_mumford_mordell_lang_v5.pdf.ots` certifies `drinfeld_modules_manin_mumford_mordell_lang_v5.pdf` (SHA-256 `63f3f99be93c0b2067d3a2e6b21a8c2266eeab4c632abd2430cbc855fe7ef904`) — **Pending Bitcoin confirmation — submitted 2026-12-29 19:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25766758
- **GitHub:** https://github.com/david44hello/paper_drinfeld-modules-manin-mumford-mordell-lang/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25766758`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_drinfeld-modules-manin-mumford-mordell-lang/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_drinfeld-modules-manin-mumford-mordell-lang`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_drinfeld-modules-manin-mumford-mordell-lang (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `drinfeld_modules_manin_mumford_mordell_lang_v5.pdf` and `drinfeld_modules_manin_mumford_mordell_lang_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
