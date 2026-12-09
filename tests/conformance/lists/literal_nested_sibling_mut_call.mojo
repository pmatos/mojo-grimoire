def bump(mut x: Int) -> Int:
    x += 1
    return x


def main():
    var x = 1
    var q: List[List[Int]] = [[x], [bump(x)]]
    print(q)
