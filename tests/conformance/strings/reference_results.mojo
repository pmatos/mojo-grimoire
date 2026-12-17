def share(ref s: String) -> ref[s] String:
    return s

def text(s: String) -> String:
    return s

def main() raises:
    var s = String(12)
    ref view = share(s)
    ref copy = text(s)
    ref answer = s + s
    ref number = Int(s)
    view += String(9)
    copy += String(8)
    answer += String(7)
    number += 1
    print(s, view, copy, answer, number)
