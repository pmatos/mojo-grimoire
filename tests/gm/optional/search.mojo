def locate(values: List[Int], wanted: Int) -> Optional[Int]:
    var i = 0
    while i < len(values):
        if values[i] == wanted:
            return i
        i += 1
    return None


def main():
    var values: List[Int] = [20, 40, 20]
    var first = locate(values, 20)
    if first:
        print("found", first.value())
    print(locate(values, 40), locate(values, 30))
