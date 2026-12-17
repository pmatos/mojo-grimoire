def key(s: String) -> Int:
    return s.byte_length()

def main():
    var s = String(12)
    print(s[key(s)])
