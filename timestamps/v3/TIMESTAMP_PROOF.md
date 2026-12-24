# Cryptographic Timestamp Proof — paper_drinfeld-modules-manin-mumford-mordell-lang (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_drinfeld-modules-manin-mumford-mordell-lang (v3)`
- **Proof Package Generated:** `2026-12-24 02:32:20 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `37b88825802e01783c50b655f61152ed41b7a8a7fe98e890e61bf645206c3a5e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 02:32:14 UTC** (signed by DigiCert, serial `0x5B327312A0A40511666E1FF249A5A45C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 02:32 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `drinfeld_modules_manin_mumford_mordell_lang_v3.pdf` | 552,721 | `21fd4fb4c9df26a4c20cba76896bf8b957fc35291a8ca99b4b1c32da5302c721` |
| `drinfeld_modules_manin_mumford_mordell_lang_v3.tex` | 85,804 | `46d40480582c5270d75f73e405a40097b8325bc929bab44ce9764fa2682fac6f` |
| `drinfeld_modules_manin_mumford_mordell_lang_v3_source.zip` | 29,146 | `a5c7005c3530a50b4f73fef9e5aa70ec4054a92464e04e22ad20262194988df1` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `37b88825802e01783c50b655f61152ed41b7a8a7fe98e890e61bf645206c3a5e`) at **`2026-12-24 02:32:14 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `drinfeld_modules_manin_mumford_mordell_lang_v3.pdf.tsr` certifies `drinfeld_modules_manin_mumford_mordell_lang_v3.pdf` (SHA-256 `21fd4fb4c9df26a4c20cba76896bf8b957fc35291a8ca99b4b1c32da5302c721`) at **`2026-12-24 02:32:14 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `37b88825802e01783c50b655f61152ed41b7a8a7fe98e890e61bf645206c3a5e`) — **Pending Bitcoin confirmation — submitted 2026-12-24 02:32 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `drinfeld_modules_manin_mumford_mordell_lang_v3.pdf.ots` certifies `drinfeld_modules_manin_mumford_mordell_lang_v3.pdf` (SHA-256 `21fd4fb4c9df26a4c20cba76896bf8b957fc35291a8ca99b4b1c32da5302c721`) — **Pending Bitcoin confirmation — submitted 2026-12-24 02:32 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25586357
- **GitHub:** https://github.com/david44hello/paper_drinfeld-modules-manin-mumford-mordell-lang/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25586357`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_drinfeld-modules-manin-mumford-mordell-lang/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_drinfeld-modules-manin-mumford-mordell-lang`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_drinfeld-modules-manin-mumford-mordell-lang (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `drinfeld_modules_manin_mumford_mordell_lang_v3.pdf` and `drinfeld_modules_manin_mumford_mordell_lang_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
