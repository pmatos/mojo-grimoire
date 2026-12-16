def len(x: Int) -> Int:
    return x + 3


def main():
    var r = range(6)
    print(len(r.end), r.__len__())
