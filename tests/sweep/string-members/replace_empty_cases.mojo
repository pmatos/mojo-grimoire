def main():
    print(String("éa").replace("", "-"))
    print(String("").replace("", "-"))
    print(String("").replace("a", "-"))
    print(String("abc").replace("", ""))
    print(String("aXbXc").replace("X", "XX"))
    print(String("aaaa").replace("aa", "a"))
