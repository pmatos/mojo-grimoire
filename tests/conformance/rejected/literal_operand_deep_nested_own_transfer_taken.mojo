def take2(var b: List[List[Int]]) -> Int:
    return len(b)


def show2(q: List[List[List[Int]]], n: Int):
    print(q, n)


def main():
    var b: List[List[Int]] = [[1]]
    show2([[[b[0][0]]], b^], take2(b^))
