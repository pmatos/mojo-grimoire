def boom() raises -> Int:
    return 1


def main():
    var c = True
    print(boom() if c else "a")
