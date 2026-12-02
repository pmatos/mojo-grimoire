def same(a: Bool) -> ref [a] Bool:
    return a


def main():
    var k = True
    print(same(k))
