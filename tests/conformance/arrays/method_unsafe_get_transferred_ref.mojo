def main():
    var a = [1, 2, 0]
    ref r = a[0]
    print(a^.unsafe_get(r))
