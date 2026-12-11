def never_taken() -> Bool:
    return False


def main():
    var i = 0
    var total = 0
    while i < 10:
        if never_taken(): continue
        total += i
        i += 1
    print("total", total)
