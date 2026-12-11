def never_taken() -> Bool:
    return False


def main():
    var i = 0
    var s = 0
    while i < 1000000 and s >= 0:
        if never_taken(): continue
        s += i
        i += 1
    print(s)
