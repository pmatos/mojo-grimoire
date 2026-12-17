@fieldwise_init
struct Entry(ImplicitlyCopyable, Movable):
    var open: Bool
    var value: String
    var closed: Bool

def main():
    var rows: List[Entry] = [Entry(True, String(12), False)]
    rows[0].value += String(9)
    print(rows[0].value, rows.byte_length())
    var names = List[String]()
    names.reserve(9)
    names.append(rows[0].value)
    print(names, String(names), names.byte_length(), names.capacity())
