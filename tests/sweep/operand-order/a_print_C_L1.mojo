def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k * 100


def main():
    var k = 1
    print(bump(k), [k])
    print("k", k)
