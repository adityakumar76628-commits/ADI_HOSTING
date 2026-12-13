ADI Hosting - Clean File Manager + No Bot Update

Changes:
- Removed yash_bot.py launcher, Telegram bot manager, token settings and bot API routes.
- Removed bot-related terminal commands and dashboard links.
- File Manager hides OS/cache/temp/backup artifacts and lists identical-content files once.
- Duplicate files are hidden from the list only; nothing is deleted from disk.
- Existing user accounts, users.json, files, projects and account workspaces are preserved.

Update:
1. Stop server with CTRL+C.
2. Back up yash.py and index.html.
3. Replace both files from this ZIP.
4. Keep yash_auth.sqlite3, users.json and all data/workspace folders.
5. Start: python yash.py

Note: Existing yash_bot.py file, if present, is not run or required; you may archive/delete it yourself after confirming it is not needed. This update does not delete uploaded user files.
