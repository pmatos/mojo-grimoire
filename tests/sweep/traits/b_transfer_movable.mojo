def same[T: Writable & Movable](var x: T) -> T:
    return x^


def main():
    var n = 5
    print(same(n^))
