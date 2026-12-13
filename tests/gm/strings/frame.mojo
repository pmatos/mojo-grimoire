def frame(payload: String) -> String:
    var result = String()
    result += String(payload.byte_length())
    result += ":"
    result += payload
    result += ","
    return result^


def main():
    print(frame("Mojo"))
    print(frame("東京"))
    print(frame(""))
