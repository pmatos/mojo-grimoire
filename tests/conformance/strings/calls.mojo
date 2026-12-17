def share(ref s: String) -> ref[s] String:
    return s

def tag(var s: String) -> String:
    s += String(False)
    return s

def main():
    var text: String
    text = String(42)
    ref alias = share(text)
    alias += String(True)
    print(tag(text).lower(), text)
    print(tag(text^).upper())
    text = String()
    print(text.byte_length(), Bool(text))
