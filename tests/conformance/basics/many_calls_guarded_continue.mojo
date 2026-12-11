def never_taken() -> Bool:
    return False


def inc(k: Int) -> Int:
    return k + 1


def main():
    var i = 0
    var s = 0
    while i < 800000:
        if never_taken(): continue
        s = inc(s)
        i += 1
    print(s)
