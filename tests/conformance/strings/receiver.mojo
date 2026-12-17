def main():
    var s = String(True)
    print(s, s.lower(), s.upper(), s)
    print(String(False).upper().lower().byte_length(), String(42).startswith(String(4)))
    s = String(11211)
    print(s.startswith(String(21), 2), s.endswith(String(21), 1, 4))
