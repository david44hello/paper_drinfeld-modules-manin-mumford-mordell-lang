# Cryptographic Timestamp Proof — paper_drinfeld-modules-manin-mumford-mordell-lang (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_drinfeld-modules-manin-mumford-mordell-lang (v4)`
- **Proof Package Generated:** `2026-12-24 16:50:35 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `33fb1e225228a90b5f6a620b40b8f174a36659f6ba4e06449c5ebfcb84c1c260`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 16:50:29 UTC** (signed by DigiCert, serial `0x84A13E0971EF4F349572ED8E5D4409F0`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 16:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `drinfeld_modules_manin_mumford_mordell_lang_v4.pdf` | 694,272 | `0ec15a0c9b04308aa4fb2af8f1c729387aa646ef289acd7513131d742dc64c12` |
| `drinfeld_modules_manin_mumford_mordell_lang_v4.tex` | 109,454 | `03835d8c7be4383e5c56e14983f1248b1760c3450fa9e0785424561e63228f7f` |
| `drinfeld_modules_manin_mumford_mordell_lang_v4_source.zip` | 110,088 | `cb0200a4b22be0efe50bf00b0e70967be21f9eee761b71f6df47826324c4461e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `33fb1e225228a90b5f6a620b40b8f174a36659f6ba4e06449c5ebfcb84c1c260`) at **`2026-12-24 16:50:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `drinfeld_modules_manin_mumford_mordell_lang_v4.pdf.tsr` certifies `drinfeld_modules_manin_mumford_mordell_lang_v4.pdf` (SHA-256 `0ec15a0c9b04308aa4fb2af8f1c729387aa646ef289acd7513131d742dc64c12`) at **`2026-12-24 16:50:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `33fb1e225228a90b5f6a620b40b8f174a36659f6ba4e06449c5ebfcb84c1c260`) — **Pending Bitcoin confirmation — submitted 2026-12-24 16:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `drinfeld_modules_manin_mumford_mordell_lang_v4.pdf.ots` certifies `drinfeld_modules_manin_mumford_mordell_lang_v4.pdf` (SHA-256 `0ec15a0c9b04308aa4fb2af8f1c729387aa646ef289acd7513131d742dc64c12`) — **Pending Bitcoin confirmation — submitted 2026-12-24 16:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25607619
- **GitHub:** https://github.com/david44hello/paper_drinfeld-modules-manin-mumford-mordell-lang/tree/v4
- **Wayback Machine** (`https://zenodo.org/records/25607619`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_drinfeld-modules-manin-mumford-mordell-lang/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_drinfeld-modules-manin-mumford-mordell-lang`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_drinfeld-modules-manin-mumford-mordell-lang (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `drinfeld_modules_manin_mumford_mordell_lang_v4.pdf` and `drinfeld_modules_manin_mumford_mordell_lang_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
