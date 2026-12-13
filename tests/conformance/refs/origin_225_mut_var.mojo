def same(mut a: Int) -> ref [a] Int:
    return a


def main():
    var x: Int = 1
    ref r = same(x)
    r = 9
    print(x, same(x))
