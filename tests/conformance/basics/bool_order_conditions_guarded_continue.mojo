def never_taken() -> Bool:
    return False


def main():
    var a = False
    if a < True:
        print("lt")
    while a < True:
        if never_taken(): continue
        a = True
        print("loop")
    print(not (a > False), (a < a) or (a >= a))
