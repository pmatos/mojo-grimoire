def main():
    var a = [1, 2, 0]
    print(a^.unsafe_get(a.unsafe_get(0)))
