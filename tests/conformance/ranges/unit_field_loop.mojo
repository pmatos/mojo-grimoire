def main():
    var a = range(1)
    a.curr = 9223372036854775807
    a.end = -9223372036854775807
    var n = 0
    for i in a:
        print(i)
        n += 1
        if n == 4:
            break
    print(n)

    var b = range(0, 1)
    b.start = 9223372036854775807
    b.end = -9223372036854775807
    n = 0
    for i in b:
        print(i)
        n += 1
        if n == 4:
            break
    print(n)
