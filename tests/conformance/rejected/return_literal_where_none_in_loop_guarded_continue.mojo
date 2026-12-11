def never_taken() -> Bool:
    return False


def g(k: Int):
    var i = 0
    while i < k:
        if never_taken(): continue
        i += 1
        if i == 2:
            return [i]

def main():
    g(3)
