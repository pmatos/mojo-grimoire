def first(a: List[Int], b: Int) -> ref[a] List[Int]:
    return a


def bump(mut k: Int) -> Int:
    k += 1
    return k


def main():
    var k = 1
    print(first([k, 8], bump(k)))
