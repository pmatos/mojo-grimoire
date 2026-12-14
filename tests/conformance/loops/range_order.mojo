def see(n: Int) -> Int:
    print("read", n)
    return n


def advance(mut n: Int) -> Int:
    n += 2
    print("write", n)
    return n + 4


def main():
    var end = 0
    for i in range(end, advance(end), see(2)):
        end += 10
        print(i, end)
    for i in range(see(2), see(1), see(4)):
        print(i)
    print(end)
