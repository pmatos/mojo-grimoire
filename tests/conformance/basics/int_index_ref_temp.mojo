def same(ref a: Int) -> ref [a] Int:
    return a


def main():
    var k = 7
    ref r = same(k[0])
    k = 9
    print(r)
