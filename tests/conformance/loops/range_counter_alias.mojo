def add(mut x: Int):
    x += 8


def use(var x: Int):
    add(x)
    print("local", x)


def main():
    for i in range(2):
        use(i^)
        print(i^, i)
        ref a = i^
        add(a)
        ref b = a
        b += 1
        print(i, a, b)
        if i == 9:
            continue
        print("last")
