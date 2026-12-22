def boom() raises -> Int:
    return 1


def main():
    print("a" if boom() else 1)
