def ticket(prefix: String, number: Int) -> String:
    var label = prefix + "-"
    label += String(number)
    return label^


def main():
    var gate: String = "gate"
    print(ticket(gate, 17))
    print(ticket("seat", 204))
