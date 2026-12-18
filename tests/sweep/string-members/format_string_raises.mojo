def f() raises:
    var t = String("{} {}")
    print(t.format(1))


def main():
    try:
        f()
    except e:
        print("caught", e)
