def find(ref value: Int) -> ref[value] Int:
    for i in range(3):
        if i == value:
            return i
    return value


def main():
    var n = 1
    print(find(n))
