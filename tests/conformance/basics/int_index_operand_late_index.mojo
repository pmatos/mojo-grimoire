def bump(mut i: Int) -> Int:
    i += 1
    print("bump", i)
    return 100


def show(a: Int, b: Int):
    print(a, b)


def main():
    var k = 7
    var i = 0
    show(k[i], bump(i))
    print(k, i)
