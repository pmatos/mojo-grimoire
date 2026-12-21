def main() raises:
    var t = String("{}{}")
    try:
        print(t.format(1))
    except e:
        print(e)
    print(t.format(1, 2))
