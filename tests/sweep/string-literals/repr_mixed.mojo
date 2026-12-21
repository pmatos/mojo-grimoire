def main():
    print("{!r}|{!r}|{!r}|{!r}".format("it's", 'say "hi"', "a\nb\tc\\", "é\x01\x7f"))
    print("{!r}|{!r}|{!r}".format(["a", "b"], [1, 2], [True]))
    print("{!r}|{!r}|{!r}".format(String("x"), -5, False))
    print("{}|{}".format(["a", "b"], [[1], [2]]))
