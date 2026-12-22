def once(n: Int) -> Int:
    var i = n
    try:
        return i
    finally:
        i += 1
        print("cleanup", i)


def looped(n: Int) -> Int:
    for i in range(1, n):
        try:
            return i
        finally:
            print("cleanup", i)
    return -1


def main():
    print(once(2))
    print(looped(2))
