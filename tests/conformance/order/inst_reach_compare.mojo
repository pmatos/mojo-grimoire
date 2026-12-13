def bad() -> Int:
    var k: Int = [1, 2]
    return k


def main():
    if 1 > 2:
        print(bad())
    print(1)
