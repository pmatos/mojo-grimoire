def sr(mut a: Bool) -> ref [a] Bool:
    return a


def main():
    var x = True
    print(sr(x))
