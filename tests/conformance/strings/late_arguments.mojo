def change(mut value: String) -> Int:
    value += String(9)
    return 3

def main():
    var s = String(12)
    print(s, change(s), s)
    print(String(s, change(s), s))
    print(s + String(change(s)))
    print(s.byte_length(), change(s), s.byte_length())
    s += String(change(s))
    print(s)
